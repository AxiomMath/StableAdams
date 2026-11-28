module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Functoriality of the two-sided Grothendieck construction

For `F₁ : W₁ᵒᵖ ⥤ Cat`, `G₁ : W₁ ⥤ Cat`, `F₂ : W₂ᵒᵖ ⥤ Cat`, `G₂ : W₂ ⥤ Cat` (the two pairs in
possibly different universes), a base functor `Φ : W₁ ⥤ W₂` and fibrewise functors
`α w : F₁(w) ⥤ F₂(Φ w)`, `β w : G₁(w) ⥤ G₂(Φ w)` which strictly commute with the actions
(`F₁(u) ⋙ α w = α w' ⋙ F₂(Φ u)`, `G₁(u) ⋙ β w' = β w ⋙ G₂(Φ u)`), `grMap` is the induced functor
`𝒬(F₁, W₁, G₁) ⥤ 𝒬(F₂, W₂, G₂)`, `(A, w, B) ↦ (α A, Φ w, β B)`, `(u, a, b) ↦ (Φ u, α a, β b)`.
It lies over `Φ` (`grMap_proj`).
-/

open CategoryTheory Opposite

universe v₁ u₁ v₂ u₂ a₁ b₁ a₂ b₂

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.GrMap

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable {W₁ : Type u₁} [Category.{v₁} W₁] {W₂ : Type u₂} [Category.{v₂} W₂]
  {F₁ : W₁ᵒᵖ ⥤ Cat.{a₁, b₁}} {G₁ : W₁ ⥤ Cat.{a₁, b₁}}
  {F₂ : W₂ᵒᵖ ⥤ Cat.{a₂, b₂}} {G₂ : W₂ ⥤ Cat.{a₂, b₂}}
  (Φ : W₁ ⥤ W₂)
  (α : ∀ w : W₁, F₁.obj (op w) ⥤ F₂.obj (op (Φ.obj w)))
  (hα : ∀ {w w' : W₁} (u : w ⟶ w'),
    (F₁.map u.op).toFunctor ⋙ α w = α w' ⋙ (F₂.map (Φ.map u).op).toFunctor)
  (β : ∀ w : W₁, G₁.obj w ⥤ G₂.obj (Φ.obj w))
  (hβ : ∀ {w w' : W₁} (u : w ⟶ w'),
    (G₁.map u).toFunctor ⋙ β w' = β w ⋙ (G₂.map (Φ.map u)).toFunctor)

lemma chainA {𝒞 : Type*} [Category 𝒞] {P Q Q' R S₁ S₂ T : 𝒞} (X : P ⟶ Q) (a a' : Q = Q')
    (Y : Q' ⟶ R) (b : R = S₁) (c : S₁ = S₂) (d : S₂ = T) (e : R = T) :
    X ≫ eqToHom a ≫ Y ≫ eqToHom b ≫ eqToHom c ≫ eqToHom d = X ≫ eqToHom a' ≫ Y ≫ eqToHom e := by
  subst b c d; simp

lemma chainB {𝒞 : Type*} [Category 𝒞] {P S₁ S₂ Q R T : 𝒞} (a : P = S₁) (b : S₁ = S₂)
    (c : S₂ = Q) (e : P = Q) (Y : Q ⟶ R) (Z : R ⟶ T) :
    eqToHom a ≫ eqToHom b ≫ eqToHom c ≫ Y ≫ Z = eqToHom e ≫ Y ≫ Z := by
  subst a b c; simp

lemma map_eqToHom_comp {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (H : 𝒞 ⥤ 𝒟) {A B : 𝒞}
    {C : 𝒟} (p : A = B) (q : H.obj B = C) :
    H.map (eqToHom p) ≫ eqToHom q = eqToHom (by subst p; exact q) := by
  subst p; simp

lemma eqToHom_comp_map_eqToHom {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (H : 𝒞 ⥤ 𝒟)
    {A B : 𝒞} {C : 𝒟} (p : A = B) (q : C = H.obj A) :
    eqToHom q ≫ H.map (eqToHom p) = eqToHom (by subst p; exact q) := by
  subst p; simp

lemma heq_eqToHom_eqToHom' {𝒞 : Type*} [Category 𝒞] {A B B' : 𝒞} (p : A = B) (r : A = B')
    (h : B = B') : HEq (eqToHom p) (eqToHom r) := by
  subst h; rfl

lemma heq_eqToHom_eqToHom'' {𝒞 : Type*} [Category 𝒞] {A A' B : 𝒞} (p : A = B) (r : A' = B)
    (h : A = A') : HEq (eqToHom p) (eqToHom r) := by
  subst h; rfl

lemma id_a (X : Obj F₁ G₁) : Hom.a (𝟙 X) = eqToHom (F_id_obj X.w X.A).symm := rfl
lemma id_b (X : Obj F₁ G₁) : Hom.b (𝟙 X) = eqToHom (G_id_obj X.w X.B) := rfl

lemma hom_ext_heq {X Y : Obj F₂ G₂} {f g : X ⟶ Y} (hu : Hom.u f = Hom.u g)
    (ha : HEq (Hom.a f) (Hom.a g)) (hb : HEq (Hom.b f) (Hom.b g)) : f = g := by
  obtain ⟨fu, fa, fb⟩ := f
  obtain ⟨gu, ga, gb⟩ := g
  dsimp at hu
  subst hu
  cases ha; cases hb
  rfl

/-- The arrow part of `grMap`. -/
def grHom {X Y : Obj F₁ G₁} (f : X ⟶ Y) :
    (⟨Φ.obj X.w, (α X.w).obj X.A, (β X.w).obj X.B⟩ : Obj F₂ G₂) ⟶
      ⟨Φ.obj Y.w, (α Y.w).obj Y.A, (β Y.w).obj Y.B⟩ :=
  (⟨Φ.map (Hom.u f), (α X.w).map (Hom.a f) ≫ eqToHom (Functor.congr_obj (hα (Hom.u f)) Y.A),
    eqToHom (Functor.congr_obj (hβ (Hom.u f)) X.B).symm ≫ (β Y.w).map (Hom.b f)⟩ : Hom _ _)

/-- **The induced functor of two-sided Grothendieck constructions.** -/
def grMap : Obj F₁ G₁ ⥤ Obj F₂ G₂ where
  obj X := ⟨Φ.obj X.w, (α X.w).obj X.A, (β X.w).obj X.B⟩
  map f := grHom Φ α hα β hβ f
  map_id X := by
    refine hom_ext_heq (Φ.map_id X.w) ?_ ?_
    · change HEq ((α X.w).map (eqToHom (F_id_obj X.w X.A).symm) ≫
        eqToHom (Functor.congr_obj (hα (𝟙 X.w)) X.A)) _
      rw [map_eqToHom_comp]
      exact heq_eqToHom_eqToHom' _ (F_id_obj (F := F₂) (Φ.obj X.w) ((α X.w).obj X.A)).symm
        (by simp)
    · change HEq (eqToHom (Functor.congr_obj (hβ (𝟙 X.w)) X.B).symm ≫
        (β X.w).map (eqToHom (G_id_obj X.w X.B))) _
      refine (heq_of_eq (eqToHom_comp_map_eqToHom (β X.w) _ _)).trans ?_
      exact heq_eqToHom_eqToHom'' _ (G_id_obj (G := G₂) (Φ.obj X.w) ((β X.w).obj X.B))
        (by simp)
  map_comp {X Y Z} f g := by
    refine hom_ext' _ _ (Φ.map_comp (Hom.u f) (Hom.u g)) ?_ ?_
    · change ((α X.w).map (Hom.a f ≫ (F₁.map (Hom.u f).op).toFunctor.map (Hom.a g) ≫
          eqToHom (F_comp_obj _ _ Z.A)) ≫ eqToHom _) ≫ eqToHom _ =
        ((α X.w).map (Hom.a f) ≫ eqToHom _) ≫
          (F₂.map (Φ.map (Hom.u f)).op).toFunctor.map ((α Y.w).map (Hom.a g) ≫ eqToHom _) ≫
            eqToHom (F_comp_obj _ _ _)
      have e := Functor.congr_hom (hα (Hom.u f)) (Hom.a g)
      simp only [Functor.comp_map] at e
      simp only [Functor.map_comp, e, eqToHom_map, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc]
      erw [eqToHom_map]
      simp only [eqToHom_trans]
      exact chainA _ _ _ _ _ _ _ _
    · change eqToHom _ ≫ eqToHom _ ≫ (β Z.w).map (eqToHom (G_comp_obj _ _ X.B) ≫
          (G₁.map (Hom.u g)).toFunctor.map (Hom.b f) ≫ Hom.b g) =
        eqToHom (G_comp_obj _ _ _) ≫
          (G₂.map (Φ.map (Hom.u g))).toFunctor.map (eqToHom _ ≫ (β Y.w).map (Hom.b f)) ≫
            eqToHom _ ≫ (β Z.w).map (Hom.b g)
      have e := Functor.congr_hom (hβ (Hom.u g)) (Hom.b f)
      simp only [Functor.comp_map] at e
      simp only [Functor.map_comp, e, eqToHom_map, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc]
      erw [eqToHom_map]
      simp only [eqToHom_trans_assoc]
      exact chainB _ _ _ _ _ _

@[simp] lemma grMap_obj (X : Obj F₁ G₁) :
    (grMap Φ α hα β hβ).obj X = ⟨Φ.obj X.w, (α X.w).obj X.A, (β X.w).obj X.B⟩ := rfl

lemma grMap_map_u {X Y : Obj F₁ G₁} (f : X ⟶ Y) :
    Hom.u ((grMap Φ α hα β hβ).map f) = Φ.map (Hom.u f) := rfl

lemma grMap_map_a {X Y : Obj F₁ G₁} (f : X ⟶ Y) :
    Hom.a ((grMap Φ α hα β hβ).map f) =
      (α X.w).map (Hom.a f) ≫ eqToHom (Functor.congr_obj (hα (Hom.u f)) Y.A) := rfl

lemma grMap_map_b {X Y : Obj F₁ G₁} (f : X ⟶ Y) :
    Hom.b ((grMap Φ α hα β hβ).map f) =
      eqToHom (Functor.congr_obj (hβ (Hom.u f)) X.B).symm ≫ (β Y.w).map (Hom.b f) := rfl

/-- `grMap` lies over `Φ`. -/
theorem grMap_proj : grMap Φ α hα β hβ ⋙ proj F₂ G₂ = proj F₁ G₁ ⋙ Φ := rfl

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.GrMap
