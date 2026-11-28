module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Restriction of Bousfield–Kan homotopy limits along functors

A functor `G : J' ⥤ J` induces `Over.post G : J'/j' ⥤ J/G(j')`, hence a natural map of nerve
diagrams `N(J'/–) ⟶ N(J/G(–))`, and by precomposition the restriction
`holim F ⟶ holim (G ⋙ F)`. Restriction is natural in `F`, is the identity along `𝟭 J`, and
satisfies `res (G' ⋙ G) = res G ≫ res G'` on the nose.
-/

universe w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J J' J'' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] [Category.{v₁} J'']

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
lemma over_map_comp_post (G : J' ⥤ J) {a b : J'} (f : a ⟶ b) :
    Over.map f ⋙ Over.post G = Over.post G ⋙ Over.map (G.map f) :=
  Functor.ext_of_iso (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _)))
    (fun Y ↦ by
      change Over.mk (G.map (Y.hom ≫ f)) = Over.mk (G.map Y.hom ≫ G.map f)
      rw [G.map_comp])
    (fun _ ↦ by ext; simp [Over.eqToHom_left])

lemma nerveMap_comp {C D E : Type u₁} [Category.{v₁} C] [Category.{v₁} D] [Category.{v₁} E]
    (F : C ⥤ D) (G : D ⥤ E) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

/-- The map of nerve diagrams `N(J'/–) ⟶ N(J/G(–))` induced by `G`. -/
noncomputable def restrictNerve (G : J' ⥤ J) :
    overNerve.{w} J' ⟶ G ⋙ overNerve.{w} J where
  app a := SSet.uliftFunctor.map (nerveMap (Over.post (X := a) G))
  naturality {a b} f := by
    change SSet.uliftFunctor.map (nerveMap (Over.map f)) ≫ SSet.uliftFunctor.map
        (nerveMap (Over.post G)) =
      SSet.uliftFunctor.map (nerveMap (Over.post G)) ≫
        SSet.uliftFunctor.map (nerveMap (Over.map (G.map f)))
    rw [← Functor.map_comp, ← Functor.map_comp, ← nerveMap_comp, ← nerveMap_comp,
      over_map_comp_post]

lemma restrictNerve_id : restrictNerve.{w} (𝟭 J) = 𝟙 _ := by
  ext a : 2
  change SSet.uliftFunctor.map (nerveMap (Over.post (X := a) (𝟭 J))) = 𝟙 _
  have : Over.post (X := a) (𝟭 J) = 𝟭 _ := rfl
  rw [this]
  exact SSet.uliftFunctor.map_id _

lemma restrictNerve_comp (G : J' ⥤ J) (G' : J'' ⥤ J') :
    restrictNerve.{w} (G' ⋙ G) =
      restrictNerve.{w} G' ≫ Functor.whiskerLeft G' (restrictNerve.{w} G) := by
  ext a : 2
  change SSet.uliftFunctor.map (nerveMap (Over.post (X := a) (G' ⋙ G))) =
    SSet.uliftFunctor.map (nerveMap (Over.post G')) ≫ SSet.uliftFunctor.map (nerveMap (Over.post G))
  rw [Over.post_comp, nerveMap_comp, Functor.map_comp]

/-- **Restriction of homotopy limits** along `G : J' ⥤ J`. -/
noncomputable def holimRestrict (G : J' ⥤ J) (F : J ⥤ SSet.{w}) :
    (holim J).obj F ⟶ (holim J').obj (G ⋙ F) where
  app n := TypeCat.ofHom fun η =>
    Functor.whiskerRight (restrictNerve.{w} G) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft G η
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    change Functor.whiskerRight (restrictNerve.{w} G) (tensorRight (SSet.stdSimplex.obj m.unop)) ≫
        Functor.whiskerLeft G (cylMap f.unop ≫ (η : cyl.{w} (J := J) n.unop ⟶ lift F)) =
      cylMap f.unop ≫ Functor.whiskerRight (restrictNerve.{w} G)
        (tensorRight (SSet.stdSimplex.obj n.unop)) ≫ Functor.whiskerLeft G η
    ext a : 2
    have hnat := ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
      (SSet.stdSimplex.map f.unop)).naturality ((restrictNerve.{w} G).app a)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, cylMap]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat)

lemma holimRestrict_app (G : J' ⥤ J) (F : J ⥤ SSet.{w}) (n : SimplexCategoryᵒᵖ)
    (η : cyl.{w} (J := J) n.unop ⟶ lift F) :
    (holimRestrict G F).app n η =
      Functor.whiskerRight (restrictNerve.{w} G) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
        Functor.whiskerLeft G η :=
  rfl

lemma holim_map_app {F F' : J ⥤ SSet.{w}} (α : F ⟶ F') (n : SimplexCategoryᵒᵖ)
    (η : cyl.{w} (J := J) n.unop ⟶ lift F) :
    ((holim J).map α).app n η = η ≫ Functor.whiskerRight α SSet.uliftFunctor :=
  rfl

/-- Restriction along the identity is the identity. -/
lemma holimRestrict_id (F : J ⥤ SSet.{w}) : holimRestrict (𝟭 J) F = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change Functor.whiskerRight (restrictNerve.{w} (𝟭 J)) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft (𝟭 J) (η : cyl.{w} (J := J) n.unop ⟶ lift F) = η
  rw [restrictNerve_id]
  ext a : 2
  simp
  rfl

/-- Restriction is strictly compatible with composition of index functors. -/
lemma holimRestrict_comp (G : J' ⥤ J) (G' : J'' ⥤ J') (F : J ⥤ SSet.{w}) :
    holimRestrict (G' ⋙ G) F = holimRestrict G F ≫ holimRestrict G' (G ⋙ F) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change Functor.whiskerRight (restrictNerve.{w} (G' ⋙ G)) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft (G' ⋙ G) (η : cyl.{w} (J := J) n.unop ⟶ lift F) =
    Functor.whiskerRight (restrictNerve.{w} G') (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft G' (Functor.whiskerRight (restrictNerve.{w} G)
        (tensorRight (SSet.stdSimplex.obj n.unop)) ≫ Functor.whiskerLeft G η)
  rw [restrictNerve_comp]
  ext a : 2
  simp
  rfl

/-- Restriction is natural in the diagram. -/
lemma holimRestrict_naturality (G : J' ⥤ J) {F F' : J ⥤ SSet.{w}} (α : F ⟶ F') :
    holimRestrict G F ≫ (holim J').map (Functor.whiskerLeft G α) =
      (holim J).map α ≫ holimRestrict G F' := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  change (Functor.whiskerRight (restrictNerve.{w} G) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft G (η : cyl.{w} (J := J) n.unop ⟶ lift F)) ≫
        Functor.whiskerRight (Functor.whiskerLeft G α) SSet.uliftFunctor =
    Functor.whiskerRight (restrictNerve.{w} G) (tensorRight (SSet.stdSimplex.obj n.unop)) ≫
      Functor.whiskerLeft G (η ≫ Functor.whiskerRight α SSet.uliftFunctor)
  ext a : 2
  simp
  rfl

end HoLim

end StableAdams.EtaleHomotopyType
